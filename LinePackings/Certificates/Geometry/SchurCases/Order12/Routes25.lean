module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block25
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch6
public import LinePackings.Certificates.Cases.Order12.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes25
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2063, .support (SupportBatch6.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨2064, .support (SupportBatch6.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok47 (by rfl) (by rfl))⟩,
  ⟨2065, .positive (stress1Chunk_sound StressBatch0.ok13 2065 (by decide))⟩,
  ⟨2066, .support (SupportBatch6.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨2067, .support (SupportBatch6.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨2068, .support (SupportBatch6.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨2069, .support (SupportBatch6.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok48 (by rfl) (by rfl))⟩,
  ⟨2070, .positive (stress1Chunk_sound StressBatch0.ok14 2070 (by decide))⟩,
  ⟨2071, .support (SupportBatch6.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨2072, .support (SupportBatch6.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨2073, .support (SupportBatch6.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨2074, .support (SupportBatch6.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch6.ok49 (by rfl) (by rfl))⟩,
  ⟨2075, .support (SupportBatch7.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨2076, .support (SupportBatch7.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨2077, .support (SupportBatch7.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨2078, .support (SupportBatch7.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok0 (by rfl) (by rfl))⟩,
  ⟨2079, .support (SupportBatch7.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨2080, .support (SupportBatch7.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨2081, .support (SupportBatch7.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨2082, .support (SupportBatch7.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok1 (by rfl) (by rfl))⟩,
  ⟨2083, .support (SupportBatch7.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨2084, .support (SupportBatch7.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨2085, .support (SupportBatch7.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨2086, .support (SupportBatch7.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok2 (by rfl) (by rfl))⟩,
  ⟨2088, .support (SupportBatch7.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨2089, .support (SupportBatch7.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨2090, .support (SupportBatch7.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨2091, .support (SupportBatch7.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok3 (by rfl) (by rfl))⟩,
  ⟨2092, .support (SupportBatch7.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨2093, .support (SupportBatch7.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨2094, .support (SupportBatch7.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨2095, .support (SupportBatch7.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok4 (by rfl) (by rfl))⟩,
  ⟨2096, .support (SupportBatch7.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨2097, .support (SupportBatch7.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨2098, .support (SupportBatch7.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨2099, .support (SupportBatch7.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok5 (by rfl) (by rfl))⟩,
  ⟨2100, .support (SupportBatch7.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨2101, .support (SupportBatch7.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨2103, .support (SupportBatch7.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨2104, .support (SupportBatch7.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok6 (by rfl) (by rfl))⟩,
  ⟨2105, .support (SupportBatch7.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨2106, .support (SupportBatch7.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok7 (by rfl) (by rfl))⟩,
  ⟨2107, .support (SupportBatch7.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok7 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block25.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block25.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes25
