module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block226
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch48

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes226
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨12939, .support (SupportBatch48.hints7[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨12940, .support (SupportBatch48.hints7[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨12942, .support (SupportBatch48.hints7[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok7 (by rfl) (by rfl))⟩,
  ⟨12943, .support (SupportBatch48.hints8[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨12944, .positive (stress1Chunk_sound StressBatch2.ok12 12944 (by decide))⟩,
  ⟨12945, .support (SupportBatch48.hints8[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨12946, .support (SupportBatch48.hints8[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨12947, .support (SupportBatch48.hints8[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok8 (by rfl) (by rfl))⟩,
  ⟨12948, .support (SupportBatch48.hints9[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨12949, .support (SupportBatch48.hints9[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨12950, .support (SupportBatch48.hints9[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨12951, .support (SupportBatch48.hints9[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok9 (by rfl) (by rfl))⟩,
  ⟨12952, .support (SupportBatch48.hints10[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨12953, .support (SupportBatch48.hints10[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨12954, .support (SupportBatch48.hints10[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨12955, .support (SupportBatch48.hints10[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok10 (by rfl) (by rfl))⟩,
  ⟨12956, .support (SupportBatch48.hints11[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨12957, .support (SupportBatch48.hints11[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨12958, .support (SupportBatch48.hints11[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨12959, .support (SupportBatch48.hints11[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok11 (by rfl) (by rfl))⟩,
  ⟨12960, .support (SupportBatch48.hints12[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨12961, .support (SupportBatch48.hints12[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨12962, .support (SupportBatch48.hints12[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨12963, .support (SupportBatch48.hints12[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok12 (by rfl) (by rfl))⟩,
  ⟨12964, .support (SupportBatch48.hints13[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨12965, .support (SupportBatch48.hints13[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨12966, .support (SupportBatch48.hints13[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨12967, .support (SupportBatch48.hints13[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok13 (by rfl) (by rfl))⟩,
  ⟨12968, .support (SupportBatch48.hints14[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨12969, .support (SupportBatch48.hints14[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨12970, .support (SupportBatch48.hints14[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨12971, .support (SupportBatch48.hints14[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok14 (by rfl) (by rfl))⟩,
  ⟨12972, .support (SupportBatch48.hints15[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨12973, .support (SupportBatch48.hints15[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨12974, .support (SupportBatch48.hints15[2]!) (SupportMask.supportB_at (k := 2) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨12976, .support (SupportBatch48.hints15[3]!) (SupportMask.supportB_at (k := 3) SupportBatch48.ok15 (by rfl) (by rfl))⟩,
  ⟨12977, .support (SupportBatch48.hints16[0]!) (SupportMask.supportB_at (k := 0) SupportBatch48.ok16 (by rfl) (by rfl))⟩,
  ⟨12978, .support (SupportBatch48.hints16[1]!) (SupportMask.supportB_at (k := 1) SupportBatch48.ok16 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block226.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block226.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes226
