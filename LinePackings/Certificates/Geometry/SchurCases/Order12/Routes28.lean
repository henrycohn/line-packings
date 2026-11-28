module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block28
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch7

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes28
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2206, .support (SupportBatch7.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨2207, .support (SupportBatch7.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨2208, .support (SupportBatch7.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨2209, .support (SupportBatch7.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok29 (by rfl) (by rfl))⟩,
  ⟨2212, .support (SupportBatch7.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨2213, .support (SupportBatch7.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨2214, .support (SupportBatch7.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨2215, .support (SupportBatch7.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok30 (by rfl) (by rfl))⟩,
  ⟨2216, .support (SupportBatch7.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨2217, .support (SupportBatch7.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨2219, .positive (stress1Chunk_sound StressBatch0.ok14 2219 (by decide))⟩,
  ⟨2220, .support (SupportBatch7.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨2221, .support (SupportBatch7.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok31 (by rfl) (by rfl))⟩,
  ⟨2222, .support (SupportBatch7.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨2223, .positive (stress1Chunk_sound StressBatch0.ok14 2223 (by decide))⟩,
  ⟨2224, .positive (stress1Chunk_sound StressBatch0.ok14 2224 (by decide))⟩,
  ⟨2225, .support (SupportBatch7.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨2226, .support (SupportBatch7.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨2227, .support (SupportBatch7.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok32 (by rfl) (by rfl))⟩,
  ⟨2228, .support (SupportBatch7.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨2229, .support (SupportBatch7.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨2230, .support (SupportBatch7.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨2231, .support (SupportBatch7.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok33 (by rfl) (by rfl))⟩,
  ⟨2232, .support (SupportBatch7.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨2233, .support (SupportBatch7.hints34[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨2234, .positive (stress1Chunk_sound StressBatch0.ok14 2234 (by decide))⟩,
  ⟨2235, .support (SupportBatch7.hints34[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨2236, .support (SupportBatch7.hints34[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok34 (by rfl) (by rfl))⟩,
  ⟨2237, .support (SupportBatch7.hints35[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨2238, .support (SupportBatch7.hints35[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨2239, .support (SupportBatch7.hints35[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨2240, .support (SupportBatch7.hints35[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok35 (by rfl) (by rfl))⟩,
  ⟨2241, .support (SupportBatch7.hints36[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨2242, .positive (stress1Chunk_sound StressBatch0.ok14 2242 (by decide))⟩,
  ⟨2243, .support (SupportBatch7.hints36[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨2244, .support (SupportBatch7.hints36[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨2245, .positive (stress1Chunk_sound StressBatch0.ok14 2245 (by decide))⟩,
  ⟨2246, .support (SupportBatch7.hints36[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok36 (by rfl) (by rfl))⟩,
  ⟨2247, .support (SupportBatch7.hints37[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨2248, .positive (stress1Chunk_sound StressBatch0.ok14 2248 (by decide))⟩,
  ⟨2249, .support (SupportBatch7.hints37[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨2250, .support (SupportBatch7.hints37[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨2251, .support (SupportBatch7.hints37[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok37 (by rfl) (by rfl))⟩,
  ⟨2252, .support (SupportBatch7.hints38[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨2253, .positive (stress1Chunk_sound StressBatch0.ok14 2253 (by decide))⟩,
  ⟨2254, .support (SupportBatch7.hints38[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨2255, .support (SupportBatch7.hints38[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨2256, .support (SupportBatch7.hints38[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok38 (by rfl) (by rfl))⟩,
  ⟨2257, .support (SupportBatch7.hints39[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨2258, .support (SupportBatch7.hints39[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨2259, .support (SupportBatch7.hints39[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨2260, .support (SupportBatch7.hints39[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok39 (by rfl) (by rfl))⟩,
  ⟨2261, .support (SupportBatch7.hints40[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨2262, .support (SupportBatch7.hints40[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨2263, .support (SupportBatch7.hints40[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨2264, .support (SupportBatch7.hints40[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok40 (by rfl) (by rfl))⟩,
  ⟨2265, .positive (stress1Chunk_sound StressBatch0.ok14 2265 (by decide))⟩,
  ⟨2266, .support (SupportBatch7.hints41[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨2267, .support (SupportBatch7.hints41[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨2268, .positive (stress1Chunk_sound StressBatch0.ok14 2268 (by decide))⟩,
  ⟨2269, .support (SupportBatch7.hints41[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨2270, .support (SupportBatch7.hints41[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok41 (by rfl) (by rfl))⟩,
  ⟨2271, .support (SupportBatch7.hints42[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨2272, .support (SupportBatch7.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨2273, .support (SupportBatch7.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨2274, .support (SupportBatch7.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok42 (by rfl) (by rfl))⟩,
  ⟨2275, .positive (stress1Chunk_sound StressBatch0.ok14 2275 (by decide))⟩]

theorem accepted : ∀ r ∈ Block28.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block28.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes28
