module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block31
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes31
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2378, .support (SupportBatch8.hints16[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨2379, .support (SupportBatch8.hints17[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨2380, .support (SupportBatch8.hints17[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨2381, .support (SupportBatch8.hints17[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨2382, .support (SupportBatch8.hints17[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok17 (by rfl) (by rfl))⟩,
  ⟨2383, .support (SupportBatch8.hints18[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨2384, .support (SupportBatch8.hints18[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨2385, .support (SupportBatch8.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨2386, .support (SupportBatch8.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok18 (by rfl) (by rfl))⟩,
  ⟨2387, .support (SupportBatch8.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨2388, .support (SupportBatch8.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨2389, .support (SupportBatch8.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨2390, .support (SupportBatch8.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok19 (by rfl) (by rfl))⟩,
  ⟨2391, .support (SupportBatch8.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨2392, .support (SupportBatch8.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨2393, .support (SupportBatch8.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨2394, .support (SupportBatch8.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok20 (by rfl) (by rfl))⟩,
  ⟨2396, .support (SupportBatch8.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨2397, .support (SupportBatch8.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨2398, .support (SupportBatch8.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨2399, .support (SupportBatch8.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok21 (by rfl) (by rfl))⟩,
  ⟨2400, .support (SupportBatch8.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨2401, .support (SupportBatch8.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨2403, .support (SupportBatch8.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨2404, .support (SupportBatch8.hints22[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok22 (by rfl) (by rfl))⟩,
  ⟨2405, .support (SupportBatch8.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨2406, .support (SupportBatch8.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨2407, .support (SupportBatch8.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨2408, .support (SupportBatch8.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok23 (by rfl) (by rfl))⟩,
  ⟨2409, .support (SupportBatch8.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨2410, .support (SupportBatch8.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨2411, .positive (stress1Chunk_sound StressBatch0.ok14 2411 (by decide))⟩,
  ⟨2412, .support (SupportBatch8.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨2413, .support (SupportBatch8.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok24 (by rfl) (by rfl))⟩,
  ⟨2414, .support (SupportBatch8.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨2415, .support (SupportBatch8.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨2416, .support (SupportBatch8.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨2417, .support (SupportBatch8.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok25 (by rfl) (by rfl))⟩,
  ⟨2418, .support (SupportBatch8.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨2419, .support (SupportBatch8.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨2420, .support (SupportBatch8.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨2421, .support (SupportBatch8.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok26 (by rfl) (by rfl))⟩,
  ⟨2423, .support (SupportBatch8.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨2424, .support (SupportBatch8.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨2425, .support (SupportBatch8.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨2426, .support (SupportBatch8.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok27 (by rfl) (by rfl))⟩,
  ⟨2427, .support (SupportBatch8.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok28 (by rfl) (by rfl))⟩,
  ⟨2428, .support (SupportBatch8.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block31.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block31.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes31
