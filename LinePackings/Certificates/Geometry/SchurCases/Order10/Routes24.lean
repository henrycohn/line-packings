module

public import LinePackings.Certificates.Geometry.SchurCases.Order10.Block24
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order10.StressBatch0
public import LinePackings.Certificates.Cases.Order10.SupportBatch2

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order10.Routes24
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order10

def sources : List ((i : ℕ) × Source (entry tab10 i)) := [
  ⟨2250, .support (SupportBatch2.hints42[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨2252, .support (SupportBatch2.hints42[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨2253, .support (SupportBatch2.hints42[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok42 (by rfl) (by rfl))⟩,
  ⟨2255, .support (SupportBatch2.hints43[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨2262, .support (SupportBatch2.hints43[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨2266, .support (SupportBatch2.hints43[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨2274, .support (SupportBatch2.hints43[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok43 (by rfl) (by rfl))⟩,
  ⟨2277, .support (SupportBatch2.hints44[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨2278, .support (SupportBatch2.hints44[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨2279, .support (SupportBatch2.hints44[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨2291, .support (SupportBatch2.hints44[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok44 (by rfl) (by rfl))⟩,
  ⟨2293, .support (SupportBatch2.hints45[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨2295, .support (SupportBatch2.hints45[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨2299, .support (SupportBatch2.hints45[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨2305, .support (SupportBatch2.hints45[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok45 (by rfl) (by rfl))⟩,
  ⟨2312, .positive (stress1Chunk_sound StressBatch0.ok6 2312 (by decide))⟩,
  ⟨2313, .support (SupportBatch2.hints46[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨2317, .support (SupportBatch2.hints46[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨2319, .support (SupportBatch2.hints46[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨2321, .positive (stress1Chunk_sound StressBatch0.ok7 2321 (by decide))⟩,
  ⟨2322, .support (SupportBatch2.hints46[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok46 (by rfl) (by rfl))⟩,
  ⟨2325, .support (SupportBatch2.hints47[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨2326, .support (SupportBatch2.hints47[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨2327, .support (SupportBatch2.hints47[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok47 (by rfl) (by rfl))⟩,
  ⟨2333, .support (SupportBatch2.hints48[0]!) (SupportMask.supportB_at (k := 0) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨2339, .support (SupportBatch2.hints48[1]!) (SupportMask.supportB_at (k := 1) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨2341, .support (SupportBatch2.hints48[2]!) (SupportMask.supportB_at (k := 2) SupportBatch2.ok48 (by rfl) (by rfl))⟩,
  ⟨2344, .support (SupportBatch2.hints48[3]!) (SupportMask.supportB_at (k := 3) SupportBatch2.ok48 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block24.rows, Routed 10 (entry tab10 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 10 tab10 Block24.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order10.Routes24
