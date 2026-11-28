module

public import LinePackings.Certificates.Geometry.SchurCases.Order11.Block10
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order11.SupportBatch3
public import LinePackings.Certificates.Cases.Order11.SupportBatch4

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order11.Routes10
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order11

def sources : List ((i : ℕ) × Source (entry tab11 i)) := [
  ⟨1699, .support (SupportBatch3.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1706, .support (SupportBatch3.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok39 (by rfl) (by rfl))⟩,
  ⟨1707, .support (SupportBatch3.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1715, .support (SupportBatch3.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1732, .support (SupportBatch3.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1738, .support (SupportBatch3.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok40 (by rfl) (by rfl))⟩,
  ⟨1740, .support (SupportBatch3.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1741, .support (SupportBatch3.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1743, .support (SupportBatch3.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1744, .support (SupportBatch3.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok41 (by rfl) (by rfl))⟩,
  ⟨1757, .support (SupportBatch3.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1766, .support (SupportBatch3.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1769, .support (SupportBatch3.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1777, .support (SupportBatch3.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok42 (by rfl) (by rfl))⟩,
  ⟨1796, .support (SupportBatch3.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1828, .support (SupportBatch3.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1833, .support (SupportBatch3.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1835, .support (SupportBatch3.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok43 (by rfl) (by rfl))⟩,
  ⟨1843, .support (SupportBatch3.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨1844, .support (SupportBatch3.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨1852, .support (SupportBatch3.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok44 (by rfl) (by rfl))⟩,
  ⟨1873, .support (SupportBatch3.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1881, .support (SupportBatch3.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1884, .support (SupportBatch3.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1897, .support (SupportBatch3.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok45 (by rfl) (by rfl))⟩,
  ⟨1951, .support (SupportBatch3.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨1955, .support (SupportBatch3.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok46 (by rfl) (by rfl))⟩,
  ⟨1957, .support (SupportBatch3.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1962, .support (SupportBatch3.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1965, .support (SupportBatch3.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1968, .support (SupportBatch3.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch3.ok47 (by rfl) (by rfl))⟩,
  ⟨1970, .support (SupportBatch3.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1972, .support (SupportBatch3.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1976, .support (SupportBatch3.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok48 (by rfl) (by rfl))⟩,
  ⟨1989, .support (SupportBatch3.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨1995, .support (SupportBatch3.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨2008, .support (SupportBatch3.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch3.ok49 (by rfl) (by rfl))⟩,
  ⟨2022, .support (SupportBatch4.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨2023, .support (SupportBatch4.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨2025, .support (SupportBatch4.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok0 (by rfl) (by rfl))⟩,
  ⟨2028, .support (SupportBatch4.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2030, .support (SupportBatch4.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2035, .support (SupportBatch4.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok1 (by rfl) (by rfl))⟩,
  ⟨2059, .support (SupportBatch4.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2060, .support (SupportBatch4.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2066, .support (SupportBatch4.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok2 (by rfl) (by rfl))⟩,
  ⟨2071, .support (SupportBatch4.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2078, .support (SupportBatch4.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2082, .support (SupportBatch4.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2084, .support (SupportBatch4.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok3 (by rfl) (by rfl))⟩,
  ⟨2085, .support (SupportBatch4.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2096, .support (SupportBatch4.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2103, .support (SupportBatch4.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok4 (by rfl) (by rfl))⟩,
  ⟨2104, .support (SupportBatch4.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨2105, .support (SupportBatch4.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨2106, .support (SupportBatch4.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok5 (by rfl) (by rfl))⟩,
  ⟨2112, .support (SupportBatch4.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2114, .support (SupportBatch4.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2116, .support (SupportBatch4.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2119, .support (SupportBatch4.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok6 (by rfl) (by rfl))⟩,
  ⟨2123, .support (SupportBatch4.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2124, .support (SupportBatch4.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2125, .support (SupportBatch4.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2126, .support (SupportBatch4.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok7 (by rfl) (by rfl))⟩,
  ⟨2127, .support (SupportBatch4.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2128, .support (SupportBatch4.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2129, .support (SupportBatch4.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch4.ok8 (by rfl) (by rfl))⟩,
  ⟨2131, .support (SupportBatch4.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch4.ok8 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block10.rows, Routed 11 (entry tab11 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 11 tab11 Block10.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order11.Routes10
