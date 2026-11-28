module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block434
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.SupportBatch85

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes434
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨25911, .support (SupportBatch85.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok24 (by rfl) (by rfl))⟩,
  ⟨25916, .support (SupportBatch85.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok24 (by rfl) (by rfl))⟩,
  ⟨25919, .support (SupportBatch85.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok24 (by rfl) (by rfl))⟩,
  ⟨25922, .support (SupportBatch85.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok24 (by rfl) (by rfl))⟩,
  ⟨25935, .support (SupportBatch85.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok25 (by rfl) (by rfl))⟩,
  ⟨25936, .support (SupportBatch85.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok25 (by rfl) (by rfl))⟩,
  ⟨25937, .support (SupportBatch85.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok25 (by rfl) (by rfl))⟩,
  ⟨25939, .support (SupportBatch85.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok25 (by rfl) (by rfl))⟩,
  ⟨25941, .support (SupportBatch85.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok26 (by rfl) (by rfl))⟩,
  ⟨25942, .support (SupportBatch85.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok26 (by rfl) (by rfl))⟩,
  ⟨25943, .support (SupportBatch85.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok26 (by rfl) (by rfl))⟩,
  ⟨25944, .support (SupportBatch85.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok26 (by rfl) (by rfl))⟩,
  ⟨25945, .support (SupportBatch85.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok27 (by rfl) (by rfl))⟩,
  ⟨25946, .support (SupportBatch85.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok27 (by rfl) (by rfl))⟩,
  ⟨25948, .support (SupportBatch85.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok27 (by rfl) (by rfl))⟩,
  ⟨25953, .support (SupportBatch85.hints27[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok27 (by rfl) (by rfl))⟩,
  ⟨25954, .support (SupportBatch85.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok28 (by rfl) (by rfl))⟩,
  ⟨25955, .support (SupportBatch85.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok28 (by rfl) (by rfl))⟩,
  ⟨25956, .support (SupportBatch85.hints28[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok28 (by rfl) (by rfl))⟩,
  ⟨25957, .support (SupportBatch85.hints28[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok28 (by rfl) (by rfl))⟩,
  ⟨25958, .support (SupportBatch85.hints29[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok29 (by rfl) (by rfl))⟩,
  ⟨25961, .support (SupportBatch85.hints29[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok29 (by rfl) (by rfl))⟩,
  ⟨25962, .support (SupportBatch85.hints29[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok29 (by rfl) (by rfl))⟩,
  ⟨25963, .support (SupportBatch85.hints29[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok29 (by rfl) (by rfl))⟩,
  ⟨25964, .support (SupportBatch85.hints30[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok30 (by rfl) (by rfl))⟩,
  ⟨25965, .support (SupportBatch85.hints30[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok30 (by rfl) (by rfl))⟩,
  ⟨25967, .support (SupportBatch85.hints30[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok30 (by rfl) (by rfl))⟩,
  ⟨25969, .support (SupportBatch85.hints30[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok30 (by rfl) (by rfl))⟩,
  ⟨25971, .support (SupportBatch85.hints31[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok31 (by rfl) (by rfl))⟩,
  ⟨25974, .support (SupportBatch85.hints31[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok31 (by rfl) (by rfl))⟩,
  ⟨25976, .support (SupportBatch85.hints31[2]!) (SupportMask.supportB_at (k := 2) SupportBatch85.ok31 (by rfl) (by rfl))⟩,
  ⟨25977, .support (SupportBatch85.hints31[3]!) (SupportMask.supportB_at (k := 3) SupportBatch85.ok31 (by rfl) (by rfl))⟩,
  ⟨25978, .support (SupportBatch85.hints32[0]!) (SupportMask.supportB_at (k := 0) SupportBatch85.ok32 (by rfl) (by rfl))⟩,
  ⟨25980, .support (SupportBatch85.hints32[1]!) (SupportMask.supportB_at (k := 1) SupportBatch85.ok32 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block434.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block434.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes434
