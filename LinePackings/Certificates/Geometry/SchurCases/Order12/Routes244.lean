module

public import LinePackings.Certificates.Geometry.SchurCases.Order12.Block244
public import LinePackings.Certificates.Geometry.SphericalStressRouting
public import LinePackings.Certificates.Cases.Order12.StressBatch2
public import LinePackings.Certificates.Cases.Order12.SupportBatch51

/-! # Exact positive-support coverage for the original stress hints
-/

@[expose] public section
namespace LinePackings.Certificates.Schur.Cases.Order12.Routes244
open Census.PackedDisk LinePackings.Certificates.Map LinePackings.Certificates.Cases.Order12

def sources : List ((i : ℕ) × Source (entry tab12 i)) := [
  ⟨13940, .support (SupportBatch51.hints18[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨13942, .support (SupportBatch51.hints18[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok18 (by rfl) (by rfl))⟩,
  ⟨13943, .support (SupportBatch51.hints19[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨13944, .support (SupportBatch51.hints19[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨13946, .support (SupportBatch51.hints19[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨13947, .support (SupportBatch51.hints19[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok19 (by rfl) (by rfl))⟩,
  ⟨13949, .support (SupportBatch51.hints20[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok20 (by rfl) (by rfl))⟩,
  ⟨13950, .support (SupportBatch51.hints20[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok20 (by rfl) (by rfl))⟩,
  ⟨13951, .support (SupportBatch51.hints20[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok20 (by rfl) (by rfl))⟩,
  ⟨13952, .support (SupportBatch51.hints20[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok20 (by rfl) (by rfl))⟩,
  ⟨13954, .support (SupportBatch51.hints21[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨13956, .positive (stress1Chunk_sound StressBatch2.ok12 13956 (by decide))⟩,
  ⟨13957, .support (SupportBatch51.hints21[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨13958, .support (SupportBatch51.hints21[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨13960, .support (SupportBatch51.hints21[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok21 (by rfl) (by rfl))⟩,
  ⟨13961, .positive (stress1Chunk_sound StressBatch2.ok12 13961 (by decide))⟩,
  ⟨13962, .support (SupportBatch51.hints22[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨13963, .support (SupportBatch51.hints22[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨13964, .support (SupportBatch51.hints22[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok22 (by rfl) (by rfl))⟩,
  ⟨13971, .support (SupportBatch51.hints23[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨13972, .support (SupportBatch51.hints23[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨13989, .support (SupportBatch51.hints23[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨13991, .support (SupportBatch51.hints23[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok23 (by rfl) (by rfl))⟩,
  ⟨13996, .support (SupportBatch51.hints24[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨13997, .support (SupportBatch51.hints24[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨13999, .support (SupportBatch51.hints24[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨14001, .support (SupportBatch51.hints24[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok24 (by rfl) (by rfl))⟩,
  ⟨14002, .support (SupportBatch51.hints25[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨14003, .support (SupportBatch51.hints25[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨14004, .support (SupportBatch51.hints25[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨14005, .support (SupportBatch51.hints25[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok25 (by rfl) (by rfl))⟩,
  ⟨14006, .support (SupportBatch51.hints26[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨14008, .support (SupportBatch51.hints26[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨14009, .support (SupportBatch51.hints26[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨14010, .support (SupportBatch51.hints26[3]!) (SupportMask.supportB_at (k := 3) SupportBatch51.ok26 (by rfl) (by rfl))⟩,
  ⟨14012, .support (SupportBatch51.hints27[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨14014, .support (SupportBatch51.hints27[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨14015, .support (SupportBatch51.hints27[2]!) (SupportMask.supportB_at (k := 2) SupportBatch51.ok27 (by rfl) (by rfl))⟩,
  ⟨14017, .support (SupportBatch51.hints28[0]!) (SupportMask.supportB_at (k := 0) SupportBatch51.ok28 (by rfl) (by rfl))⟩,
  ⟨14018, .support (SupportBatch51.hints28[1]!) (SupportMask.supportB_at (k := 1) SupportBatch51.ok28 (by rfl) (by rfl))⟩]

theorem accepted : ∀ r ∈ Block244.rows, Routed 12 (entry tab12 r.1) r.2 :=
  checkRoutes_sound _ _ (by decide +kernel : checkRoutes 12 tab12 Block244.rows sources = true)

end LinePackings.Certificates.Schur.Cases.Order12.Routes244
