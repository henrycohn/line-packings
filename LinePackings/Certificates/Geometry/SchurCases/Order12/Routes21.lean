module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block21
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch5
public import LinePackings.Certificates.Cases.Order12.SupportBatch6

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes21
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨1822, .support (SupportBatch5.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok46 (by rfl) (by rfl))⟩,
  ⟨1823, .support (SupportBatch5.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨1824, .support (SupportBatch5.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨1826, .support (SupportBatch5.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨1827, .support (SupportBatch5.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok47 (by rfl) (by rfl))⟩,
  ⟨1828, .support (SupportBatch5.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨1829, .support (SupportBatch5.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨1830, .support (SupportBatch5.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨1831, .support (SupportBatch5.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok48 (by rfl) (by rfl))⟩,
  ⟨1834, .support (SupportBatch5.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨1835, .support (SupportBatch5.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨1836, .support (SupportBatch5.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨1837, .support (SupportBatch5.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch5.ok49 (by rfl) (by rfl))⟩,
  ⟨1838, .support (SupportBatch6.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨1839, .support (SupportBatch6.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨1840, .support (SupportBatch6.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨1841, .support (SupportBatch6.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok0 (by rfl) (by rfl))⟩,
  ⟨1842, .support (SupportBatch6.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨1844, .support (SupportBatch6.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨1845, .support (SupportBatch6.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨1848, .support (SupportBatch6.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok1 (by rfl) (by rfl))⟩,
  ⟨1853, .support (SupportBatch6.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨1855, .support (SupportBatch6.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨1857, .support (SupportBatch6.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨1858, .support (SupportBatch6.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok2 (by rfl) (by rfl))⟩,
  ⟨1859, .support (SupportBatch6.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨1860, .support (SupportBatch6.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨1861, .support (SupportBatch6.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨1863, .positive (stress1Chunk_sound StressBatch0.ok13 1863 (by decide))⟩,
  ⟨1864, .support (SupportBatch6.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok3 (by rfl) (by rfl))⟩,
  ⟨1865, .positive (stress1Chunk_sound StressBatch0.ok13 1865 (by decide))⟩,
  ⟨1866, .positive (stress1Chunk_sound StressBatch0.ok13 1866 (by decide))⟩,
  ⟨1867, .positive (stress1Chunk_sound StressBatch0.ok13 1867 (by decide))⟩,
  ⟨1868, .positive (stress1Chunk_sound StressBatch0.ok13 1868 (by decide))⟩,
  ⟨1869, .positive (stress1Chunk_sound StressBatch0.ok13 1869 (by decide))⟩,
  ⟨1870, .support (SupportBatch6.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨1871, .positive (stress1Chunk_sound StressBatch0.ok13 1871 (by decide))⟩,
  ⟨1872, .support (SupportBatch6.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨1873, .support (SupportBatch6.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨1874, .support (SupportBatch6.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok4 (by rfl) (by rfl))⟩,
  ⟨1875, .support (SupportBatch6.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨1876, .positive (stress1Chunk_sound StressBatch0.ok13 1876 (by decide))⟩,
  ⟨1877, .positive (stress1Chunk_sound StressBatch0.ok13 1877 (by decide))⟩,
  ⟨1878, .positive (stress1Chunk_sound StressBatch0.ok13 1878 (by decide))⟩,
  ⟨1879, .positive (stress1Chunk_sound StressBatch0.ok13 1879 (by decide))⟩,
  ⟨1880, .positive (stress1Chunk_sound StressBatch0.ok13 1880 (by decide))⟩,
  ⟨1883, .support (SupportBatch6.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨1884, .support (SupportBatch6.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨1885, .support (SupportBatch6.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok5 (by rfl) (by rfl))⟩,
  ⟨1886, .support (SupportBatch6.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨1887, .support (SupportBatch6.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨1889, .support (SupportBatch6.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨1890, .support (SupportBatch6.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok6 (by rfl) (by rfl))⟩,
  ⟨1891, .support (SupportBatch6.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨1893, .support (SupportBatch6.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨1894, .support (SupportBatch6.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨1895, .support (SupportBatch6.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok7 (by rfl) (by rfl))⟩,
  ⟨1896, .support (SupportBatch6.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨1897, .support (SupportBatch6.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨1898, .support (SupportBatch6.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨1899, .support (SupportBatch6.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok8 (by rfl) (by rfl))⟩,
  ⟨1900, .support (SupportBatch6.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨1901, .support (SupportBatch6.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨1902, .support (SupportBatch6.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨1903, .support (SupportBatch6.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok9 (by rfl) (by rfl))⟩,
  ⟨1904, .support (SupportBatch6.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok10 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block21.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block21.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes21
