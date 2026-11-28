module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block30
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes30
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2333, .support (SupportBatch8.hints6[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨2334, .support (SupportBatch8.hints6[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨2335, .support (SupportBatch8.hints6[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨2336, .support (SupportBatch8.hints6[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok6 (by rfl) (by rfl))⟩,
  ⟨2337, .support (SupportBatch8.hints7[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨2338, .support (SupportBatch8.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨2339, .support (SupportBatch8.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨2340, .support (SupportBatch8.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok7 (by rfl) (by rfl))⟩,
  ⟨2341, .support (SupportBatch8.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨2342, .support (SupportBatch8.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨2343, .support (SupportBatch8.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨2344, .support (SupportBatch8.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok8 (by rfl) (by rfl))⟩,
  ⟨2345, .support (SupportBatch8.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨2346, .support (SupportBatch8.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨2347, .support (SupportBatch8.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨2348, .support (SupportBatch8.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok9 (by rfl) (by rfl))⟩,
  ⟨2349, .support (SupportBatch8.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨2350, .support (SupportBatch8.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨2351, .support (SupportBatch8.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨2352, .support (SupportBatch8.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok10 (by rfl) (by rfl))⟩,
  ⟨2353, .support (SupportBatch8.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨2354, .support (SupportBatch8.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨2355, .support (SupportBatch8.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨2357, .support (SupportBatch8.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok11 (by rfl) (by rfl))⟩,
  ⟨2358, .support (SupportBatch8.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨2359, .support (SupportBatch8.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨2360, .support (SupportBatch8.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨2361, .support (SupportBatch8.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok12 (by rfl) (by rfl))⟩,
  ⟨2362, .support (SupportBatch8.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨2363, .support (SupportBatch8.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨2364, .support (SupportBatch8.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨2365, .support (SupportBatch8.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok13 (by rfl) (by rfl))⟩,
  ⟨2366, .support (SupportBatch8.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨2368, .support (SupportBatch8.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨2369, .support (SupportBatch8.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨2370, .support (SupportBatch8.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok14 (by rfl) (by rfl))⟩,
  ⟨2371, .support (SupportBatch8.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨2372, .support (SupportBatch8.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨2373, .support (SupportBatch8.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨2374, .support (SupportBatch8.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok15 (by rfl) (by rfl))⟩,
  ⟨2375, .support (SupportBatch8.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨2376, .support (SupportBatch8.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok16 (by rfl) (by rfl))⟩,
  ⟨2377, .support (SupportBatch8.hints16[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block30.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block30.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes30
