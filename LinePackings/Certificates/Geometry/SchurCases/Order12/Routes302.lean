module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block302
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch62

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes302
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨17937, .support (SupportBatch62.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok25 (by rfl) (by rfl))⟩,
  ⟨17938, .support (SupportBatch62.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok26 (by rfl) (by rfl))⟩,
  ⟨17939, .support (SupportBatch62.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok26 (by rfl) (by rfl))⟩,
  ⟨17940, .support (SupportBatch62.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok26 (by rfl) (by rfl))⟩,
  ⟨17941, .support (SupportBatch62.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok26 (by rfl) (by rfl))⟩,
  ⟨17942, .support (SupportBatch62.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok27 (by rfl) (by rfl))⟩,
  ⟨17943, .support (SupportBatch62.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok27 (by rfl) (by rfl))⟩,
  ⟨17944, .support (SupportBatch62.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok27 (by rfl) (by rfl))⟩,
  ⟨17945, .support (SupportBatch62.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok27 (by rfl) (by rfl))⟩,
  ⟨17946, .support (SupportBatch62.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok28 (by rfl) (by rfl))⟩,
  ⟨17947, .support (SupportBatch62.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok28 (by rfl) (by rfl))⟩,
  ⟨17948, .support (SupportBatch62.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok28 (by rfl) (by rfl))⟩,
  ⟨17949, .support (SupportBatch62.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok28 (by rfl) (by rfl))⟩,
  ⟨17951, .support (SupportBatch62.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok29 (by rfl) (by rfl))⟩,
  ⟨17952, .support (SupportBatch62.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok29 (by rfl) (by rfl))⟩,
  ⟨17953, .support (SupportBatch62.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok29 (by rfl) (by rfl))⟩,
  ⟨17954, .support (SupportBatch62.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok29 (by rfl) (by rfl))⟩,
  ⟨17955, .support (SupportBatch62.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok30 (by rfl) (by rfl))⟩,
  ⟨17956, .support (SupportBatch62.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok30 (by rfl) (by rfl))⟩,
  ⟨17957, .support (SupportBatch62.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok30 (by rfl) (by rfl))⟩,
  ⟨17958, .support (SupportBatch62.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok30 (by rfl) (by rfl))⟩,
  ⟨17959, .support (SupportBatch62.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok31 (by rfl) (by rfl))⟩,
  ⟨17960, .support (SupportBatch62.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok31 (by rfl) (by rfl))⟩,
  ⟨17962, .support (SupportBatch62.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok31 (by rfl) (by rfl))⟩,
  ⟨17963, .support (SupportBatch62.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok31 (by rfl) (by rfl))⟩,
  ⟨17964, .support (SupportBatch62.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok32 (by rfl) (by rfl))⟩,
  ⟨17965, .support (SupportBatch62.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok32 (by rfl) (by rfl))⟩,
  ⟨17966, .support (SupportBatch62.hints32[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok32 (by rfl) (by rfl))⟩,
  ⟨17967, .support (SupportBatch62.hints32[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok32 (by rfl) (by rfl))⟩,
  ⟨17969, .support (SupportBatch62.hints33[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok33 (by rfl) (by rfl))⟩,
  ⟨17970, .support (SupportBatch62.hints33[1]!) (SupportMask.supportB_at (k := 1) SupportBatch62.ok33 (by rfl) (by rfl))⟩,
  ⟨17971, .support (SupportBatch62.hints33[2]!) (SupportMask.supportB_at (k := 2) SupportBatch62.ok33 (by rfl) (by rfl))⟩,
  ⟨17972, .support (SupportBatch62.hints33[3]!) (SupportMask.supportB_at (k := 3) SupportBatch62.ok33 (by rfl) (by rfl))⟩,
  ⟨17973, .support (SupportBatch62.hints34[0]!) (SupportMask.supportB_at (k := 0) SupportBatch62.ok34 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block302.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block302.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes302
