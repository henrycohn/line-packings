module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block29
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch0
public import LinePackings.Certificates.Cases.Order12.SupportBatch7
public import LinePackings.Certificates.Cases.Order12.SupportBatch8

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes29
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨2276, .support (SupportBatch7.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨2277, .support (SupportBatch7.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨2278, .support (SupportBatch7.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨2279, .support (SupportBatch7.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok43 (by rfl) (by rfl))⟩,
  ⟨2280, .support (SupportBatch7.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨2281, .support (SupportBatch7.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨2282, .support (SupportBatch7.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨2283, .support (SupportBatch7.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok44 (by rfl) (by rfl))⟩,
  ⟨2284, .support (SupportBatch7.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨2285, .support (SupportBatch7.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨2286, .support (SupportBatch7.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨2287, .positive (stress1Chunk_sound StressBatch0.ok14 2287 (by decide))⟩,
  ⟨2288, .support (SupportBatch7.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok45 (by rfl) (by rfl))⟩,
  ⟨2289, .support (SupportBatch7.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨2290, .support (SupportBatch7.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨2291, .support (SupportBatch7.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨2292, .support (SupportBatch7.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok46 (by rfl) (by rfl))⟩,
  ⟨2293, .positive (stress1Chunk_sound StressBatch0.ok14 2293 (by decide))⟩,
  ⟨2294, .support (SupportBatch7.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨2295, .positive (stress1Chunk_sound StressBatch0.ok14 2295 (by decide))⟩,
  ⟨2298, .support (SupportBatch7.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨2299, .support (SupportBatch7.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨2300, .support (SupportBatch7.hints47[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok47 (by rfl) (by rfl))⟩,
  ⟨2301, .support (SupportBatch7.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨2302, .support (SupportBatch7.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨2303, .support (SupportBatch7.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨2304, .support (SupportBatch7.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok48 (by rfl) (by rfl))⟩,
  ⟨2305, .support (SupportBatch7.hints49[0]!) (SupportMask.supportB_at (k := 0) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨2306, .support (SupportBatch7.hints49[1]!) (SupportMask.supportB_at (k := 1) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨2307, .support (SupportBatch7.hints49[2]!) (SupportMask.supportB_at (k := 2) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨2308, .support (SupportBatch7.hints49[3]!) (SupportMask.supportB_at (k := 3) SupportBatch7.ok49 (by rfl) (by rfl))⟩,
  ⟨2309, .support (SupportBatch8.hints0[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨2310, .support (SupportBatch8.hints0[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨2311, .support (SupportBatch8.hints0[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨2312, .support (SupportBatch8.hints0[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok0 (by rfl) (by rfl))⟩,
  ⟨2313, .support (SupportBatch8.hints1[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨2314, .support (SupportBatch8.hints1[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨2315, .support (SupportBatch8.hints1[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨2316, .support (SupportBatch8.hints1[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok1 (by rfl) (by rfl))⟩,
  ⟨2317, .support (SupportBatch8.hints2[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨2318, .support (SupportBatch8.hints2[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨2319, .support (SupportBatch8.hints2[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨2320, .support (SupportBatch8.hints2[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok2 (by rfl) (by rfl))⟩,
  ⟨2321, .support (SupportBatch8.hints3[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨2322, .support (SupportBatch8.hints3[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨2323, .support (SupportBatch8.hints3[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨2324, .support (SupportBatch8.hints3[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok3 (by rfl) (by rfl))⟩,
  ⟨2325, .support (SupportBatch8.hints4[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨2326, .support (SupportBatch8.hints4[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨2327, .support (SupportBatch8.hints4[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨2328, .support (SupportBatch8.hints4[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok4 (by rfl) (by rfl))⟩,
  ⟨2329, .support (SupportBatch8.hints5[0]!) (SupportMask.supportB_at (k := 0) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨2330, .support (SupportBatch8.hints5[1]!) (SupportMask.supportB_at (k := 1) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨2331, .support (SupportBatch8.hints5[2]!) (SupportMask.supportB_at (k := 2) SupportBatch8.ok5 (by rfl) (by rfl))⟩,
  ⟨2332, .support (SupportBatch8.hints5[3]!) (SupportMask.supportB_at (k := 3) SupportBatch8.ok5 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block29.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block29.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes29
